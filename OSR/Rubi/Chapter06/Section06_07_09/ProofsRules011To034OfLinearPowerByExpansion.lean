module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules001To014OfLinearPower
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules015To028OfLinearPowerByExpansion
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules029To050WithProductsOfHyperbolicFunctions
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: quotients by `a + b sinh` and `a + b cosh` as linear combinations, for all exponents -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopy_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopy.conditions rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopy.body rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopy.result rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopy.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨⟨Hm, Dtanh, Hn⟩, -, H0⟩ := hF
  have zN := L.pow.ne_zero _ _ Hn
  have hN := L.shift (e := n + -1 * 1) (r := P.pow (I.fn .tanh (c + d * x)) n * (I.fn .tanh (c + d * x))⁻¹) 1 (-1) Hn rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have nC := L.fn.tanh_ne _ Dtanh
  have dC := L.fn.sech_of _ nC
  have dc := L.cosh_defined (c + d * x)
  have ds := L.sinh_defined (c + d * x)
  simp only [hN.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.fn .tanh (c + d * x)) n = N at *
  simp only [L.fn.sech_eq, L.fn.tanh_eq] at *
  generalize I.fn .sinh (c + d * x) = S at *
  generalize I.fn .cosh (c + d * x) = C at *
  generalize P.pow (e + f * x) m = M at *
  have n0 := left_ne_zero_of_mul zN
  field_simp
  ring

theorem rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopy_holds_real : rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopy.HoldsForAllExponents .real := rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopy_holds_of_laws .real

theorem rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopy_holds_complex : rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_07_09Rule011LinearPowerTimesTanhPowerOverLinearInSinhExpansionListCopy_holds_of_laws .complex

theorem rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopy_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopy.conditions rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopy.body rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopy.result rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopy.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨⟨Hm, Dcoth, Hn⟩, -, H0⟩ := hF
  have zN := L.pow.ne_zero _ _ Hn
  have hN := L.shift (e := n + -1 * 1) (r := P.pow (I.fn .coth (c + d * x)) n * (I.fn .coth (c + d * x))⁻¹) 1 (-1) Hn rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have nS := L.fn.coth_ne _ Dcoth
  have dS := L.fn.csch_of _ nS
  have dc := L.cosh_defined (c + d * x)
  have ds := L.sinh_defined (c + d * x)
  simp only [hN.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.fn .coth (c + d * x)) n = N at *
  simp only [L.fn.coth_eq, L.fn.csch_eq] at *
  generalize I.fn .sinh (c + d * x) = S at *
  generalize I.fn .cosh (c + d * x) = C at *
  generalize P.pow (e + f * x) m = M at *
  have n0 := left_ne_zero_of_mul zN
  field_simp
  ring

theorem rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopy_holds_real : rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopy.HoldsForAllExponents .real := rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopy_holds_of_laws .real

theorem rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopy_holds_complex : rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionListCopy_holds_of_laws .complex

theorem rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansion_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansion.conditions rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansion.body rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansion.result rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨⟨Hm, Dcoth, Hn⟩, -, H0⟩ := hF
  have zN := L.pow.ne_zero _ _ Hn
  have hN := L.shift (e := n + -1 * 1) (r := P.pow (I.fn .coth (c + d * x)) n * (I.fn .coth (c + d * x))⁻¹) 1 (-1) Hn rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have nS := L.fn.coth_ne _ Dcoth
  have dS := L.fn.csch_of _ nS
  have dc := L.cosh_defined (c + d * x)
  have ds := L.sinh_defined (c + d * x)
  simp only [hN.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.fn .coth (c + d * x)) n = N at *
  simp only [L.fn.coth_eq] at *
  generalize I.fn .sinh (c + d * x) = S at *
  generalize I.fn .cosh (c + d * x) = C at *
  generalize P.pow (e + f * x) m = M at *
  have n0 := left_ne_zero_of_mul zN
  field_simp
  ring

theorem rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansion_holds_real : rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansion.HoldsForAllExponents .real := rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansion_holds_of_laws .real

theorem rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansion_holds_complex : rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_07_09Rule013LinearPowerTimesCothPowerOverLinearInSinhExpansion_holds_of_laws .complex

theorem rubi06_07_09Rule017LinearPowerTimesSechPowerOverLinearInSinhExpansion_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule017LinearPowerTimesSechPowerOverLinearInSinhExpansion.conditions rubi06_07_09Rule017LinearPowerTimesSechPowerOverLinearInSinhExpansion.body rubi06_07_09Rule017LinearPowerTimesSechPowerOverLinearInSinhExpansion.result rubi06_07_09Rule017LinearPowerTimesSechPowerOverLinearInSinhExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule017LinearPowerTimesSechPowerOverLinearInSinhExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨⟨Hm, Dsech, Hn⟩, -, H0⟩ := hF
  have zN := L.pow.ne_zero _ _ Hn
  have hN := L.shift (e := n + -1 * 2) (r := P.pow (I.fn .sech (c + d * x)) n * (I.fn .sech (c + d * x) ^ 2)⁻¹) 1 (-2) Hn rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have nC := L.fn.sech_ne _ Dsech
  have dC := L.fn.sech_of _ nC
  have dc := L.cosh_defined (c + d * x)
  have ds := L.sinh_defined (c + d * x)
  simp only [hN.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.fn .sech (c + d * x)) n = N at *
  simp only [L.fn.sech_eq] at *
  have hr := L.fn.hsq (c + d * x)
  have hq := hc.2
  generalize I.fn .sinh (c + d * x) = S at *
  generalize I.fn .cosh (c + d * x) = C at *
  generalize P.pow (e + f * x) m = M at *
  field_simp
  ring_nf
  simp only [hr]
  ring

theorem rubi06_07_09Rule017LinearPowerTimesSechPowerOverLinearInSinhExpansion_holds_real : rubi06_07_09Rule017LinearPowerTimesSechPowerOverLinearInSinhExpansion.HoldsForAllExponents .real := rubi06_07_09Rule017LinearPowerTimesSechPowerOverLinearInSinhExpansion_holds_of_laws .real

theorem rubi06_07_09Rule017LinearPowerTimesSechPowerOverLinearInSinhExpansion_holds_complex : rubi06_07_09Rule017LinearPowerTimesSechPowerOverLinearInSinhExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_07_09Rule017LinearPowerTimesSechPowerOverLinearInSinhExpansion_holds_of_laws .complex

theorem rubi06_07_09Rule018LinearPowerTimesCschPowerOverLinearInCoshExpansion_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule018LinearPowerTimesCschPowerOverLinearInCoshExpansion.conditions rubi06_07_09Rule018LinearPowerTimesCschPowerOverLinearInCoshExpansion.body rubi06_07_09Rule018LinearPowerTimesCschPowerOverLinearInCoshExpansion.result rubi06_07_09Rule018LinearPowerTimesCschPowerOverLinearInCoshExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule018LinearPowerTimesCschPowerOverLinearInCoshExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨⟨Hm, Dcsch, Hn⟩, -, H0⟩ := hF
  have zN := L.pow.ne_zero _ _ Hn
  have hN := L.shift (e := n + -1 * 2) (r := P.pow (I.fn .csch (c + d * x)) n * (I.fn .csch (c + d * x) ^ 2)⁻¹) 1 (-2) Hn rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have nS := L.fn.csch_ne _ Dcsch
  have dS := L.fn.csch_of _ nS
  have dc := L.cosh_defined (c + d * x)
  have ds := L.sinh_defined (c + d * x)
  simp only [hN.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.fn .csch (c + d * x)) n = N at *
  simp only [L.fn.csch_eq] at *
  have hr := L.fn.hsq (c + d * x)
  have hq : a ^ 2 - b ^ 2 ≠ 0 := fun h => hc.2 (by linear_combination h)
  rw [show a ^ 2 + -1 * b ^ 2 = a ^ 2 - b ^ 2 by ring]
  generalize I.fn .sinh (c + d * x) = S at *
  generalize I.fn .cosh (c + d * x) = C at *
  generalize P.pow (e + f * x) m = M at *
  field_simp
  ring_nf
  simp only [hr]
  ring

theorem rubi06_07_09Rule018LinearPowerTimesCschPowerOverLinearInCoshExpansion_holds_real : rubi06_07_09Rule018LinearPowerTimesCschPowerOverLinearInCoshExpansion.HoldsForAllExponents .real := rubi06_07_09Rule018LinearPowerTimesCschPowerOverLinearInCoshExpansion_holds_of_laws .real

theorem rubi06_07_09Rule018LinearPowerTimesCschPowerOverLinearInCoshExpansion_holds_complex : rubi06_07_09Rule018LinearPowerTimesCschPowerOverLinearInCoshExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_07_09Rule018LinearPowerTimesCschPowerOverLinearInCoshExpansion_holds_of_laws .complex

theorem rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopy_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopy.conditions rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopy.body rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopy.result rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopy.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨⟨Hm, Dcsch, Hn⟩, -, H0⟩ := hF
  have zN := L.pow.ne_zero _ _ Hn
  have hN := L.shift (e := n + -1 * 1) (r := P.pow (I.fn .csch (c + d * x)) n * (I.fn .csch (c + d * x))⁻¹) 1 (-1) Hn rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have nS := L.fn.csch_ne _ Dcsch
  have dS := L.fn.csch_of _ nS
  have dc := L.cosh_defined (c + d * x)
  have ds := L.sinh_defined (c + d * x)
  simp only [hN.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.fn .csch (c + d * x)) n = N at *
  simp only [L.fn.csch_eq] at *
  generalize I.fn .sinh (c + d * x) = S at *
  generalize I.fn .cosh (c + d * x) = C at *
  generalize P.pow (e + f * x) m = M at *
  field_simp
  ring

theorem rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopy_holds_real : rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopy.HoldsForAllExponents .real := rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopy_holds_of_laws .real

theorem rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopy_holds_complex : rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_07_09Rule019LinearPowerTimesCschPowerOverLinearInSinhExpansionListCopy_holds_of_laws .complex

theorem rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopy_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopy.conditions rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopy.body rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopy.result rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopy.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨⟨Hm, Dsech, Hn⟩, -, H0⟩ := hF
  have zN := L.pow.ne_zero _ _ Hn
  have hN := L.shift (e := n + -1 * 1) (r := P.pow (I.fn .sech (c + d * x)) n * (I.fn .sech (c + d * x))⁻¹) 1 (-1) Hn rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have nC := L.fn.sech_ne _ Dsech
  have dC := L.fn.sech_of _ nC
  have dc := L.cosh_defined (c + d * x)
  have ds := L.sinh_defined (c + d * x)
  simp only [hN.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.fn .sech (c + d * x)) n = N at *
  simp only [L.fn.sech_eq] at *
  generalize I.fn .sinh (c + d * x) = S at *
  generalize I.fn .cosh (c + d * x) = C at *
  generalize P.pow (e + f * x) m = M at *
  field_simp
  ring

theorem rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopy_holds_real : rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopy.HoldsForAllExponents .real := rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopy_holds_of_laws .real

theorem rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopy_holds_complex : rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionListCopy_holds_of_laws .complex

theorem rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopy_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopy.conditions rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopy.body rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopy.result rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopy.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨⟨Hm, -, Hp⟩, Dcoth, Hn⟩, -, H0⟩ := hF
  have zZ := L.pow.ne_zero _ _ Hp
  have hZ := L.shift (e := p + -1 * 1) (r := P.pow (I.fn .cosh (c + d * x)) p * (I.fn .cosh (c + d * x))⁻¹) 1 (-1) Hp rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have zN := L.pow.ne_zero _ _ Hn
  have nS := L.fn.coth_ne _ Dcoth
  have dS := L.fn.csch_of _ nS
  have dc := L.cosh_defined (c + d * x)
  have ds := L.sinh_defined (c + d * x)
  simp only [hZ.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.fn .cosh (c + d * x)) p = Z at *
  generalize P.pow (I.fn .coth (c + d * x)) n = N at *
  simp only [L.fn.coth_eq] at *
  generalize I.fn .sinh (c + d * x) = S at *
  generalize I.fn .cosh (c + d * x) = C at *
  generalize P.pow (e + f * x) m = M at *
  have n0 := left_ne_zero_of_mul zN
  field_simp
  ring

theorem rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopy_holds_real : rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopy.HoldsForAllExponents .real := rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopy_holds_of_laws .real

theorem rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopy_holds_complex : rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopy_holds_of_laws .complex

theorem rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopy_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopy.conditions rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopy.body rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopy.result rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopy.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨⟨Hm, Dsech, Hp⟩, Dtanh, Hn⟩, -, H0⟩ := hF
  have zZ := L.pow.ne_zero _ _ Hp
  have hZ := L.shift (e := p + 1) (r := P.pow (I.fn .sech (c + d * x)) p * I.fn .sech (c + d * x)) 1 (1) Hp rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have zN := L.pow.ne_zero _ _ Hn
  have hN := L.shift (e := n + -1 * 1) (r := P.pow (I.fn .tanh (c + d * x)) n * (I.fn .tanh (c + d * x))⁻¹) 1 (-1) Hn rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have nC := L.fn.sech_ne _ Dsech
  have dC := L.fn.sech_of _ nC
  have dc := L.cosh_defined (c + d * x)
  have ds := L.sinh_defined (c + d * x)
  simp only [hZ.2, hN.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.fn .sech (c + d * x)) p = Z at *
  generalize P.pow (I.fn .tanh (c + d * x)) n = N at *
  simp only [L.fn.sech_eq, L.fn.tanh_eq] at *
  generalize I.fn .sinh (c + d * x) = S at *
  generalize I.fn .cosh (c + d * x) = C at *
  generalize P.pow (e + f * x) m = M at *
  have n0 := left_ne_zero_of_mul zN
  field_simp
  ring

theorem rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopy_holds_real : rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopy.HoldsForAllExponents .real := rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopy_holds_of_laws .real

theorem rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopy_holds_complex : rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopy_holds_of_laws .complex

theorem rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopy_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopy.conditions rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopy.body rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopy.result rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopy.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨⟨Hm, Dcsch, Hp⟩, Dcoth, Hn⟩, -, H0⟩ := hF
  have zZ := L.pow.ne_zero _ _ Hp
  have hZ := L.shift (e := p + 1) (r := P.pow (I.fn .csch (c + d * x)) p * I.fn .csch (c + d * x)) 1 (1) Hp rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have zN := L.pow.ne_zero _ _ Hn
  have hN := L.shift (e := n + -1 * 1) (r := P.pow (I.fn .coth (c + d * x)) n * (I.fn .coth (c + d * x))⁻¹) 1 (-1) Hn rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have nS := L.fn.coth_ne _ Dcoth
  have dS := L.fn.csch_of _ nS
  have dc := L.cosh_defined (c + d * x)
  have ds := L.sinh_defined (c + d * x)
  simp only [hZ.2, hN.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.fn .csch (c + d * x)) p = Z at *
  generalize P.pow (I.fn .coth (c + d * x)) n = N at *
  simp only [L.fn.coth_eq, L.fn.csch_eq] at *
  generalize I.fn .sinh (c + d * x) = S at *
  generalize I.fn .cosh (c + d * x) = C at *
  generalize P.pow (e + f * x) m = M at *
  have n0 := left_ne_zero_of_mul zN
  field_simp
  ring

theorem rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopy_holds_real : rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopy.HoldsForAllExponents .real := rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopy_holds_of_laws .real

theorem rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopy_holds_complex : rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopy_holds_of_laws .complex

theorem rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopy_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopy.conditions rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopy.body rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopy.result rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopy.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨⟨Hm, -, Hp⟩, Dcoth, Hn⟩, -, H0⟩ := hF
  have zZ := L.pow.ne_zero _ _ Hp
  have hZ := L.shift (e := p + 1) (r := P.pow (I.fn .cosh (c + d * x)) p * I.fn .cosh (c + d * x)) 1 (1) Hp rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have zN := L.pow.ne_zero _ _ Hn
  have hN := L.shift (e := n + -1 * 1) (r := P.pow (I.fn .coth (c + d * x)) n * (I.fn .coth (c + d * x))⁻¹) 1 (-1) Hn rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have nS := L.fn.coth_ne _ Dcoth
  have dS := L.fn.csch_of _ nS
  have dc := L.cosh_defined (c + d * x)
  have ds := L.sinh_defined (c + d * x)
  simp only [hZ.2, hN.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.fn .cosh (c + d * x)) p = Z at *
  generalize P.pow (I.fn .coth (c + d * x)) n = N at *
  simp only [L.fn.coth_eq] at *
  generalize I.fn .sinh (c + d * x) = S at *
  generalize I.fn .cosh (c + d * x) = C at *
  generalize P.pow (e + f * x) m = M at *
  have n0 := left_ne_zero_of_mul zN
  field_simp
  ring

theorem rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopy_holds_real : rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopy.HoldsForAllExponents .real := rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopy_holds_of_laws .real

theorem rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopy_holds_complex : rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopy_holds_of_laws .complex

theorem rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansion_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansion.conditions rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansion.body rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansion.result rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨⟨Hm, Dcsch, Hp⟩, Dcoth, Hn⟩, -, H0⟩ := hF
  have zZ := L.pow.ne_zero _ _ Hp
  have hZ := L.shift (e := p + -1 * 1) (r := P.pow (I.fn .csch (c + d * x)) p * (I.fn .csch (c + d * x))⁻¹) 1 (-1) Hp rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have zN := L.pow.ne_zero _ _ Hn
  have nS := L.fn.coth_ne _ Dcoth
  have dS := L.fn.csch_of _ nS
  have dc := L.cosh_defined (c + d * x)
  have ds := L.sinh_defined (c + d * x)
  simp only [hZ.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.fn .csch (c + d * x)) p = Z at *
  generalize P.pow (I.fn .coth (c + d * x)) n = N at *
  simp only [L.fn.coth_eq, L.fn.csch_eq] at *
  generalize I.fn .sinh (c + d * x) = S at *
  generalize I.fn .cosh (c + d * x) = C at *
  generalize P.pow (e + f * x) m = M at *
  have n0 := left_ne_zero_of_mul zN
  field_simp
  ring

theorem rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansion_holds_real : rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansion.HoldsForAllExponents .real := rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansion_holds_of_laws .real

theorem rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansion_holds_complex : rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansion_holds_of_laws .complex

theorem rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopy_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopy.conditions rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopy.body rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopy.result rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopy.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨⟨Hm, Dsech, Hp⟩, Dtanh, Hn⟩, -, H0⟩ := hF
  have zZ := L.pow.ne_zero _ _ Hp
  have hZ := L.shift (e := p + -1 * 1) (r := P.pow (I.fn .sech (c + d * x)) p * (I.fn .sech (c + d * x))⁻¹) 1 (-1) Hp rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have zN := L.pow.ne_zero _ _ Hn
  have nC := L.fn.sech_ne _ Dsech
  have dC := L.fn.sech_of _ nC
  have dc := L.cosh_defined (c + d * x)
  have ds := L.sinh_defined (c + d * x)
  simp only [hZ.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.fn .sech (c + d * x)) p = Z at *
  generalize P.pow (I.fn .tanh (c + d * x)) n = N at *
  simp only [L.fn.sech_eq, L.fn.tanh_eq] at *
  generalize I.fn .sinh (c + d * x) = S at *
  generalize I.fn .cosh (c + d * x) = C at *
  generalize P.pow (e + f * x) m = M at *
  have n0 := left_ne_zero_of_mul zN
  field_simp
  ring

theorem rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopy_holds_real : rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopy.HoldsForAllExponents .real := rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopy_holds_of_laws .real

theorem rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopy_holds_complex : rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopy_holds_of_laws .complex

theorem rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopy_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopy.conditions rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopy.body rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopy.result rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopy.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨⟨Hm, Dsech, Hp⟩, Dcsch, Hn⟩, -, H0⟩ := hF
  have zZ := L.pow.ne_zero _ _ Hp
  have zN := L.pow.ne_zero _ _ Hn
  have hN := L.shift (e := n + -1 * 1) (r := P.pow (I.fn .csch (c + d * x)) n * (I.fn .csch (c + d * x))⁻¹) 1 (-1) Hn rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have nS := L.fn.csch_ne _ Dcsch
  have nC := L.fn.sech_ne _ Dsech
  have dC := L.fn.sech_of _ nC
  have dS := L.fn.csch_of _ nS
  have dc := L.cosh_defined (c + d * x)
  have ds := L.sinh_defined (c + d * x)
  simp only [hN.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.fn .sech (c + d * x)) p = Z at *
  generalize P.pow (I.fn .csch (c + d * x)) n = N at *
  simp only [L.fn.csch_eq, L.fn.sech_eq] at *
  generalize I.fn .sinh (c + d * x) = S at *
  generalize I.fn .cosh (c + d * x) = C at *
  generalize P.pow (e + f * x) m = M at *
  field_simp
  ring

theorem rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopy_holds_real : rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopy.HoldsForAllExponents .real := rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopy_holds_of_laws .real

theorem rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopy_holds_complex : rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopy_holds_of_laws .complex

theorem rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopy_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopy.conditions rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopy.body rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopy.result rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopy.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨⟨Hm, Dcsch, Hp⟩, Dsech, Hn⟩, -, H0⟩ := hF
  have zZ := L.pow.ne_zero _ _ Hp
  have zN := L.pow.ne_zero _ _ Hn
  have hN := L.shift (e := n + -1 * 1) (r := P.pow (I.fn .sech (c + d * x)) n * (I.fn .sech (c + d * x))⁻¹) 1 (-1) Hn rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have nS := L.fn.csch_ne _ Dcsch
  have nC := L.fn.sech_ne _ Dsech
  have dC := L.fn.sech_of _ nC
  have dS := L.fn.csch_of _ nS
  have dc := L.cosh_defined (c + d * x)
  have ds := L.sinh_defined (c + d * x)
  simp only [hN.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.fn .csch (c + d * x)) p = Z at *
  generalize P.pow (I.fn .sech (c + d * x)) n = N at *
  simp only [L.fn.csch_eq, L.fn.sech_eq] at *
  generalize I.fn .sinh (c + d * x) = S at *
  generalize I.fn .cosh (c + d * x) = C at *
  generalize P.pow (e + f * x) m = M at *
  field_simp
  ring

theorem rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopy_holds_real : rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopy.HoldsForAllExponents .real := rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopy_holds_of_laws .real

theorem rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopy_holds_complex : rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopy_holds_of_laws .complex

end

end OSR.Rubi
